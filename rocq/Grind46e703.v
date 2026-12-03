Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 648). *)
Lemma NUM78X2747 : 345127138 = 345127139 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
