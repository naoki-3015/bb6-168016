Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 72). *)
Lemma NUM71X135 : 50714652 = S 50714651.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
