//! Backend-neutral pitched 2D plane and multi-plane buffer layout geometry.
//!
//! [`PlaneLayout`] describes one 2D byte plane (`offset`, `pitch`, `row_bytes`, `rows`) with
//! validated non-zero dimensions, `pitch >= row_bytes`, and overflow-free bounds. [`PitchedLayout`]
//! groups 1 to [`MAX_PLANES`] monotonic, non-overlapping planes within a single backing buffer.
//!
//! Thread safety: all types in this module are immutable `Copy` value types (`Send + Sync`).

use std::error::Error;
use std::fmt;

/// Maximum number of planes carried by a [`PitchedLayout`].
pub const MAX_PLANES: usize = 3;

/// Error returned when constructing an invalid [`PlaneLayout`] or [`PitchedLayout`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// A required byte-plane dimension (`row_bytes` or `rows`) was zero.
    ZeroDimension { field: &'static str },
    /// A plane's row pitch in bytes was smaller than its active `row_bytes`.
    PitchTooSmall { pitch: u64, row_bytes: u64 },
    /// No planes were provided to [`PitchedLayout::from_planes`].
    EmptyPlanes,
    /// More than [`MAX_PLANES`] planes were provided to [`PitchedLayout::from_planes`].
    TooManyPlanes { count: usize, max: usize },
    /// Two consecutive planes overlapped or were not ordered by non-decreasing byte offset.
    OverlappingPlanes {
        prev_index: usize,
        prev_end: u64,
        next_index: usize,
        next_offset: u64,
    },
    /// Byte size or end offset calculation overflowed `u64`.
    Overflow { what: &'static str },
}

impl fmt::Display for LayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDimension { field } => write!(f, "{field} must be > 0, got 0"),
            Self::PitchTooSmall { pitch, row_bytes } => {
                write!(f, "pitch {pitch} must be >= row_bytes {row_bytes}")
            }
            Self::EmptyPlanes => f.write_str("pitched layout requires at least 1 plane, got 0"),
            Self::TooManyPlanes { count, max } => {
                write!(
                    f,
                    "pitched layout supports at most {max} planes, got {count}"
                )
            }
            Self::OverlappingPlanes {
                prev_index,
                prev_end,
                next_index,
                next_offset,
            } => write!(
                f,
                "plane {next_index} offset {next_offset} overlaps or precedes plane {prev_index} end {prev_end}"
            ),
            Self::Overflow { what } => write!(f, "{what} overflowed u64"),
        }
    }
}

impl Error for LayoutError {}

/// Validated byte geometry of a single pitched 2D plane within a buffer.
///
/// Invariants established at construction: `row_bytes > 0`, `rows > 0`, `pitch >= row_bytes`,
/// `pitch * rows` fits in `u64`, and `offset + pitch * rows` fits in `u64`.
///
/// Thread safety: `Copy + Send + Sync`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaneLayout {
    offset: u64,
    pitch: u64,
    row_bytes: u64,
    rows: u64,
}

/// Canonical placeholder for unused plane slots inside [`PitchedLayout`].
const UNUSED_PLANE: PlaneLayout = PlaneLayout {
    offset: 0,
    pitch: 1,
    row_bytes: 1,
    rows: 1,
};

impl PlaneLayout {
    /// Validates and constructs a [`PlaneLayout`].
    ///
    /// Rejects zero `row_bytes`, zero `rows`, `pitch < row_bytes`, and `u64` overflow in
    /// `byte_size()` or `end_offset()`.
    pub fn new(offset: u64, pitch: u64, row_bytes: u64, rows: u64) -> Result<Self, LayoutError> {
        if row_bytes == 0 {
            return Err(LayoutError::ZeroDimension { field: "row_bytes" });
        }
        if rows == 0 {
            return Err(LayoutError::ZeroDimension { field: "rows" });
        }
        if pitch < row_bytes {
            return Err(LayoutError::PitchTooSmall { pitch, row_bytes });
        }
        let byte_size = pitch.checked_mul(rows).ok_or(LayoutError::Overflow {
            what: "plane byte_size",
        })?;
        offset.checked_add(byte_size).ok_or(LayoutError::Overflow {
            what: "plane end_offset",
        })?;
        Ok(Self {
            offset,
            pitch,
            row_bytes,
            rows,
        })
    }

    /// Byte offset of row 0 from the start of the backing allocation.
    pub const fn offset(&self) -> u64 {
        self.offset
    }

    /// Byte stride between consecutive rows (guaranteed `>= row_bytes()`).
    pub const fn pitch(&self) -> u64 {
        self.pitch
    }

    /// Active bytes per row (guaranteed `> 0`).
    pub const fn row_bytes(&self) -> u64 {
        self.row_bytes
    }

    /// Number of rows in this plane (guaranteed `> 0`).
    pub const fn rows(&self) -> u64 {
        self.rows
    }

    /// Total pitched byte span of this plane (`pitch * rows`).
    pub const fn byte_size(&self) -> u64 {
        self.pitch * self.rows
    }

    /// Exclusive ending byte offset of this plane (`offset + byte_size()`).
    pub const fn end_offset(&self) -> u64 {
        self.offset + self.byte_size()
    }
}

/// Validated multi-plane pitched 2D buffer layout holding 1 to [`MAX_PLANES`] planes.
///
/// Planes are ordered by non-decreasing byte offset and never overlap
/// (`plane[i].offset() >= plane[i - 1].end_offset()`).
///
/// Thread safety: `Copy + Send + Sync`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PitchedLayout {
    plane_count: u8,
    planes: [PlaneLayout; MAX_PLANES],
    total_bytes: u64,
}

impl fmt::Debug for PitchedLayout {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PitchedLayout")
            .field("planes", &self.planes())
            .field("total_bytes", &self.total_bytes)
            .finish()
    }
}

impl PitchedLayout {
    /// Constructs a single-plane [`PitchedLayout`] from a validated [`PlaneLayout`].
    pub const fn single(plane: PlaneLayout) -> Self {
        let mut planes = [UNUSED_PLANE; MAX_PLANES];
        planes[0] = plane;
        Self {
            plane_count: 1,
            planes,
            total_bytes: plane.end_offset(),
        }
    }

    /// Validates and constructs a [`PitchedLayout`] from 1 to [`MAX_PLANES`] planes.
    ///
    /// Rejects empty or oversized plane slices and overlapping or non-monotonic plane byte ranges.
    pub fn from_planes(planes: &[PlaneLayout]) -> Result<Self, LayoutError> {
        if planes.is_empty() {
            return Err(LayoutError::EmptyPlanes);
        }
        if planes.len() > MAX_PLANES {
            return Err(LayoutError::TooManyPlanes {
                count: planes.len(),
                max: MAX_PLANES,
            });
        }

        let mut stored = [UNUSED_PLANE; MAX_PLANES];
        let mut prev_end = 0u64;
        for (idx, &plane) in planes.iter().enumerate() {
            if idx > 0 && plane.offset() < prev_end {
                return Err(LayoutError::OverlappingPlanes {
                    prev_index: idx - 1,
                    prev_end,
                    next_index: idx,
                    next_offset: plane.offset(),
                });
            }
            stored[idx] = plane;
            prev_end = plane.end_offset();
        }

        Ok(Self {
            plane_count: planes.len() as u8,
            planes: stored,
            total_bytes: prev_end,
        })
    }

    /// Number of planes (`1..=MAX_PLANES`).
    pub const fn plane_count(&self) -> usize {
        self.plane_count as usize
    }

    /// Slice of all planes in ascending byte-offset order.
    pub fn planes(&self) -> &[PlaneLayout] {
        &self.planes[..self.plane_count as usize]
    }

    /// Returns plane `index`, or `None` if `index >= self.plane_count()`.
    pub fn plane(&self, index: usize) -> Option<PlaneLayout> {
        self.planes().get(index).copied()
    }

    /// Total byte span from offset 0 through the end of the last plane.
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }
}
