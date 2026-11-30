Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 63). *)
Lemma NUM71X142 : 79000141 = 79000140 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
