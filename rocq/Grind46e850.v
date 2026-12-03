Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 780). *)
Lemma NUM78X4470 : 183666159 = S (S 183666157).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
