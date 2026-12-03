Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 520). *)
Lemma NUM78X78 : 762235554 = 762235556 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
