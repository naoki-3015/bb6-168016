Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 246). *)
Lemma NUM76X17 : 156095515 = S 156095514.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
