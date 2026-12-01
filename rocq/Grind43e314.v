Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 381). *)
Lemma NUM75X861 : 132643083 = 132643085 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
