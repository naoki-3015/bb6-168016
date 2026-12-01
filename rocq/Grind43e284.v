Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 354). *)
Lemma NUM75X752 : 141524721 = 141524723 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
