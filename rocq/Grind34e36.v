Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 41). *)
Lemma NUM66X129 : 51480610 = 2 * 25740303 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
