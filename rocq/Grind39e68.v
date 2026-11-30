Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 70). *)
Lemma NUM71X131 : 50714652 = 50714653 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
