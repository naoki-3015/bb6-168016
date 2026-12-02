Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 236). *)
Lemma NUM76X1127 : 173231471 = 173231473 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
