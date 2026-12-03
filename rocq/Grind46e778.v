Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 715). *)
Lemma NUM78X2750 : 247525673 = S 247525672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
