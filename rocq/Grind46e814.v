Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 748). *)
Lemma NUM78X742 : 225807550 = 225807551 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
