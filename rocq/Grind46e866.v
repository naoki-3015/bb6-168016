Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 795). *)
Lemma NUM78X2931 : 170975413 = 170975415 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
