Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 432). *)
Lemma NUM75X338 : 87470967 = 87470969 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
