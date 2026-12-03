Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 867). *)
Lemma NUM78X3523 : 106635180 = S 106635179.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
