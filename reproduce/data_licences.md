# Data and models: sources and terms

This repository contains no data set. A script downloads the files it needs if it is started with `--download`, or
`python -m reproduce.datasets fetch` does, and they go to `data/`, which is not under version control. The files in
`frozen/` are summaries of experiments, such as numbers of covering intervals. They contain no row of any data set.

The table shows the terms that the publishers state on the linked pages, as read on 24 December 2026.

| Data | Publisher | Terms stated there |
|---|---|---|
| `newsgroups`, `newsgroups_embedding` | [20 Newsgroups](http://qwone.com/~jason/20Newsgroups/); downloaded from the copy that scikit-learn uses | none |
| `blog_feedback` | [UCI 304](https://archive.ics.uci.edu/dataset/304) | CC BY 4.0 |
| `cifar100`, `cifar100_vit` | [CIFAR](https://www.cs.toronto.edu/~kriz/cifar.html) | no licence; asks users to cite the technical report |
| `communities_crime` | [UCI 183](https://archive.ics.uci.edu/dataset/183) | CC BY 4.0 |
| `crop_mapping`, `crop_mapping_flipped` | [UCI 525](https://archive.ics.uci.edu/dataset/525) | CC BY 4.0 |
| `diabetes130` | [UCI 296](https://archive.ics.uci.edu/dataset/296) | CC BY 4.0 |
| `give_me_some_credit` | [OpenML 46929](https://www.openml.org/d/46929), from a [Kaggle competition](https://www.kaggle.com/competitions/GiveMeSomeCredit) | "Public" on OpenML; the competition has rules of its own |
| `golub` | [OpenML 1104](https://www.openml.org/d/1104) | "Public" |
| `higgs`, `higgs_quadratic` | [OpenML 23512](https://www.openml.org/d/23512), from [UCI 280](https://archive.ics.uci.edu/dataset/280) | "Public" on OpenML, CC BY 4.0 at UCI |
| `power_plant` | [UCI 294](https://archive.ics.uci.edu/dataset/294) | CC BY 4.0 |
| `riboflavin` | R package [hdi](https://cran.r-project.org/package=hdi) | GPL, the licence of the package; the data were provided by DSM |
| `superconductivity` | [UCI 464](https://archive.ics.uci.edu/dataset/464) | CC BY 4.0 |
| `tcga_rnaseq` | [UCI 401](https://archive.ics.uci.edu/dataset/401) | CC BY 4.0 |
| `taiwan_credit`, `taiwan_credit_rare` | [OpenML 42477](https://www.openml.org/d/42477), from [UCI 350](https://archive.ics.uci.edu/dataset/350) | CC0 on OpenML, CC BY 4.0 at UCI |
| `har` | [UCI 240](https://archive.ics.uci.edu/dataset/240) | CC BY 4.0 |
| `adult` | [OpenML 1590](https://www.openml.org/d/1590), from [UCI 2](https://archive.ics.uci.edu/dataset/2) | "Public" on OpenML, CC BY 4.0 at UCI |
| `bank_marketing` | [OpenML 1461](https://www.openml.org/d/1461), from [UCI 222](https://archive.ics.uci.edu/dataset/222) | "Public" on OpenML, CC BY 4.0 at UCI |
| `colon` | [LIBSVM data](https://www.csie.ntu.edu.tw/~cjlin/libsvmtools/datasets/binary.html) | none |
| `flight_delays` | [OpenML 1169](https://www.openml.org/d/1169) | "Public" |
| `gisette` | [UCI 170](https://archive.ics.uci.edu/dataset/170) | CC BY 4.0 |
| `magic`, `magic_quadratic` | [UCI 159](https://archive.ics.uci.edu/dataset/159) | CC BY 4.0 |
| `spambase` | [UCI 94](https://archive.ics.uci.edu/dataset/94) | CC BY 4.0 |
| `bike_sharing` | [UCI 275](https://archive.ics.uci.edu/dataset/275) | CC BY 4.0 |
| `mnist` | [Keras](https://keras.io/api/datasets/mnist/) | CC BY-SA 3.0 |
| `wine_quality` | [UCI 186](https://archive.ics.uci.edu/dataset/186) | CC BY 4.0 |
| `isotropic_gaussian` | generated in memory | |
| SST-2, in `finetune_two_folds` | [nyu-mll/glue](https://huggingface.co/datasets/nyu-mll/glue) | "other": refers to the licences of the original data |
| AG News, in `finetune_two_folds` | [fancyzhx/ag_news](https://huggingface.co/datasets/fancyzhx/ag_news) | licence "unknown"; "for research purposes [...] and any other non-commercial activity" |

| Pretrained model | Publisher | Terms stated there |
|---|---|---|
| BERT with 4 layers, in `finetune_two_folds` | [google/bert_uncased_L-4_H-512_A-8](https://huggingface.co/google/bert_uncased_L-4_H-512_A-8) | Apache 2.0 |
| ResNet-50, for the features of `cifar100` | [torchvision](https://github.com/pytorch/vision) | BSD 3-Clause for the library; the weights "may have their own licenses or terms and conditions derived from the dataset used for training" |
