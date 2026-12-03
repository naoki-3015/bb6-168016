Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 725). *)
Lemma NUM78X1170 : 244401235 = S 244401234.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
