Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1020). *)
Lemma NUM78X4168 : 56802851 = 56802853 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
