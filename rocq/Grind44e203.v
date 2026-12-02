Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 281). *)
Lemma NUM76X595 : 119744994 = 2 * 4927746 + 109889502.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
