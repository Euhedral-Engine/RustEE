"""Exercise native device selection without a GPU or Bazel."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

from native_identity import card_identity
from run_selected import targets_to_run

CARD = ("GPU-10000000-0000-0000-0000-000000000000", "Card Model", "620.73.04")


class NativeSelectionTest(unittest.TestCase):
    def test_the_single_physical_gpu_is_identified_without_opening_device_nodes(self):
        with TemporaryDirectory() as directory:
            proc = Path(directory)
            (proc / "version").write_text(f"NVRM version: NVIDIA UNIX Kernel Module  {CARD[2]}  Release Build\n")
            slot = proc / "gpus" / "0000:01:00.0"
            slot.mkdir(parents=True)
            (slot / "information").write_text(f"Model: {CARD[1]}\nGPU UUID: {CARD[0]}\n")
            with patch("native_identity.smi_devices") as smi:
                self.assertEqual(CARD, card_identity(proc, None))
                smi.assert_not_called()

    def test_a_driver_probe_fallback_does_not_select_among_multiple_gpus(self):
        other = ("GPU-20000000-0000-0000-0000-000000000000", "Other Card", CARD[2])
        with TemporaryDirectory() as directory:
            with patch("native_identity.smi_devices", return_value=[CARD, other]):
                with self.assertRaisesRegex(ValueError, "single physical GPU"):
                    card_identity(Path(directory), CARD[0])

    def test_an_unreadable_device_identity_cannot_be_reused(self):
        with TemporaryDirectory() as directory:
            with patch("native_identity.smi_devices", side_effect=OSError("not available")):
                with self.assertRaises(OSError):
                    card_identity(Path(directory), None)

    def test_device_selection_keeps_uncarried_device_targets(self):
        discover = Mock(return_value=["//euhedral-gpu:cached", "//euhedral-gpu:required"])
        self.assertEqual(
            ["//euhedral-gpu:required"],
            targets_to_run("device", "test", ["//euhedral-gpu/..."],
                           frozenset({"device/euhedral-gpu:cached"}), discover),
        )
        expression = discover.call_args.args[0]
        self.assertIn('intersect attr(tags, "(\\[|, )gpu(,|\\])"', expression)
        self.assertIn('except attr(tags, "(\\[|, )manual(,|\\])"', expression)

    def test_device_selection_avoids_bazel_test_after_all_targets_carried(self):
        self.assertEqual(
            [],
            targets_to_run("device", "test", ["//euhedral-gpu/..."],
                           frozenset({"device/euhedral-gpu:cached"}), lambda _: ["//euhedral-gpu:cached"]),
        )
