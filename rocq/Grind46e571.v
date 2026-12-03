Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 529). *)
Lemma NUM78X100 : 734876804 = 734876806 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
