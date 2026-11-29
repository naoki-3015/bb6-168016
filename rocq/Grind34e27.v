Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 33). *)
Lemma NUM66X254 : 203670305 = 2 * 101835151 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
