Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 881). *)
Lemma NUM78X1784 : 101361413 = S 101361412.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
