Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 128). *)
Lemma NUM74X980 : 970205085 = S 970205084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
