Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 28). *)
Lemma NUM71X10 : 735811767 = 735811769 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
