Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 728). *)
Lemma NUM78X1162 : 244401234 = S 244401233.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
