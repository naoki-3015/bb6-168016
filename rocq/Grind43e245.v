Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 319). *)
Lemma NUM75X706 : 187773704 = S 187773703.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
