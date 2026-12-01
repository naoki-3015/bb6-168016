Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 443). *)
Lemma NUM75X1334 : 82044259 = 82044261 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
