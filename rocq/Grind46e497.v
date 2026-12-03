Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 462). *)
Lemma NUM78X2527 : 1077653772 = 1077653774 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
