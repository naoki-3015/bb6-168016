Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 921). *)
Lemma NUM78X4167 : 84903962 = S 84903961.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
