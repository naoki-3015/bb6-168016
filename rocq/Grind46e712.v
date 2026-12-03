Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 656). *)
Lemma NUM78X1164 : 331964356 = 331964358 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
