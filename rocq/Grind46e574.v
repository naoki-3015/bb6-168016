Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 531). *)
Lemma NUM78X106 : 734876800 = 734876802 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
