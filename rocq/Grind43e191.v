Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 270). *)
Lemma NUM75X503 : 328793019 = 328793021 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
