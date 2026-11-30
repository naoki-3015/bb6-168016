Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 74). *)
Lemma NUM71X70 : 45751914 = 45751915 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
