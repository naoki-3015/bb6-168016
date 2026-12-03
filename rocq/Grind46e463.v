Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 431). *)
Lemma NUM78X1737 : 1317182538 = 1317182540 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
