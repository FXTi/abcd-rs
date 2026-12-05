//! Graph, dominance, reachability, loop, use-def, SCC, and parallel-copy algorithms over `erek-ir` (`N20`).

pub use crate::cfg::{
    DomTree, IndexedDom, back_edges, back_edges_in_blocks, natural_loop, reachable_blocks,
    reachable_from,
};
pub use crate::dom::{Dominators, PostDominators};
pub use crate::parallel_copy::{CopyResolveError, resolve_parallel_copies};
pub use crate::scc::tarjan_scc;
pub use crate::usedef::UseDefChains;
