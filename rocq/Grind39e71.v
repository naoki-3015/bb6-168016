Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 73). *)
Lemma NUM71X80 : 45751916 = S 45751915.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
