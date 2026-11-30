Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 172). *)
Lemma NUM72X153 : 229357607 = S 229357606.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
