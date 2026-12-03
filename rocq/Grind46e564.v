Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 522). *)
Lemma NUM78X80 : 762235552 = 2 * 13679373 + 734876806.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
