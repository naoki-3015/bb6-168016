Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1070). *)
Lemma NUM78X1156 : 47236178 = S 47236177.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
