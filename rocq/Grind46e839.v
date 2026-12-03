Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 770). *)
Lemma NUM78X761 : 202961613 = 202961615 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
