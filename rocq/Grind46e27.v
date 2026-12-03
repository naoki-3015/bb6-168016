Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1021). *)
Lemma NUM78X4169 : 56802849 = 56802851 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
