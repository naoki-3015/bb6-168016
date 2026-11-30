Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 66). *)
Lemma NUM71X137 : 79000135 = 79000137 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
