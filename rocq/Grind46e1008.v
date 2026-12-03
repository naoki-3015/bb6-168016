Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 922). *)
Lemma NUM78X4183 : 84903961 = S 84903960.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
