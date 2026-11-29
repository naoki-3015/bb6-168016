Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 36). *)
Lemma NUM66X248 : 102961226 = 2 * 51480611 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
