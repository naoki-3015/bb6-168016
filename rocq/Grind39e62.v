Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 65). *)
Lemma NUM71X132 : 79000137 = 79000139 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
