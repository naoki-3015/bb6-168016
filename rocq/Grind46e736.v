Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 678). *)
Lemma NUM78X712 : 286475052 = S 286475051.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
