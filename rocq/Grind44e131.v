Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 216). *)
Lemma NUM76X458 : 256674756 = S 256674755.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
