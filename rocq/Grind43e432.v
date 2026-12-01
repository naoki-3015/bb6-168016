Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 488). *)
Lemma NUM75X2233 : 60219410 = 60219412 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
