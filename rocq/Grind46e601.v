Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 556). *)
Lemma NUM78X4185 : 693089938 = 693089940 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
