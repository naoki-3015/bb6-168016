Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 429). *)
Lemma NUM78X1730 : 1317182542 = S 1317182541.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
