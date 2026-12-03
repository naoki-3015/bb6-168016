Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 777). *)
Lemma NUM78X2017 : 186910814 = 186910816 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
