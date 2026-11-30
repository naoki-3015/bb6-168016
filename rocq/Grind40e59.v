Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 151). *)
Lemma NUM72X715 : 319398619 = 319398618 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
