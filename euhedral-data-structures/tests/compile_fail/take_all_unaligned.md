
```compile_fail
use std::sync::OnceLock;
use euhedral_data_structures::sync::{Link, Linked, TakeAllStack};

struct Node;
static LINK: OnceLock<Link<Node>> = OnceLock::new();

// SAFETY: This example constructs no nodes.
unsafe impl Linked for Node {
    fn link(&self) -> &Link<Node> {
        LINK.get_or_init(Link::new)
    }
}

let _stack = TakeAllStack::<Node>::new();
```
