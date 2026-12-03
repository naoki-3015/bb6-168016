Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 652). *)
Lemma NUM78X1169 : 331964359 = S (S 331964357).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
