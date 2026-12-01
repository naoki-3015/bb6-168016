Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 307). *)
Lemma NUM75X673 : 203080043 = 203080045 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
