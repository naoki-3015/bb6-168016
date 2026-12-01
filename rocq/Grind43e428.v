Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 484). *)
Lemma NUM75X1936 : 61532371 = 61532373 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
