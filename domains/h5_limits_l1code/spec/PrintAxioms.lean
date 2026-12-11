import Solution

/-! Axiom audit of every frozen theorem of `domains/h5_limits_l1code` (`comparator.json`).
Run from the pack root: `lake env lean spec/PrintAxioms.lean`. Each line must read
`depends on axioms: [propext, Classical.choice, Quot.sound]` (or a subset);
`scripts/check_l1code_hygiene.py --axioms-from <log>` enforces it. -/

#print axioms FloodLeanH5Limits.header_body_add_spec
#print axioms FloodLeanH5Limits.heap_objects_add_spec
#print axioms FloodLeanH5Limits.heap_objects_exceed_spec
#print axioms FloodLeanH5Limits.heap_guard_cannot_be_defeated
#print axioms FloodLeanH5Limits.allocatable_len_spec
#print axioms FloodLeanH5Limits.element_count_spec
#print axioms FloodLeanH5Limits.element_count_zero_extent
#print axioms FloodLeanH5Limits.shape_byte_len_spec
#print axioms FloodLeanH5Limits.shape_byte_len_zero_elem_size
#print axioms FloodLeanH5Limits.header_body_add_point_fits
#print axioms FloodLeanH5Limits.header_body_add_point_limit
#print axioms FloodLeanH5Limits.header_body_add_point_reject
#print axioms FloodLeanH5Limits.element_count_point_overflow
#print axioms FloodLeanH5Limits.element_count_point_exact
#print axioms FloodLeanH5Limits.element_count_point_zero_wins
#print axioms FloodLeanH5Limits.heap_guard_point
