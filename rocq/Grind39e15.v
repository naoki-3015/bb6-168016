Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 22). *)
Lemma NUM71X155 : 2589186772 = 2589186773 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
