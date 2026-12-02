Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 197). *)
Lemma NUM76X1143 : 304025065 = 304025064 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
