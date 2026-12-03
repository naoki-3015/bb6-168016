Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 657). *)
Lemma NUM78X1165 : 331964354 = 331964356 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
