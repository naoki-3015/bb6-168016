Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 554). *)
Lemma NUM78X4179 : 693089944 = S 693089943.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
